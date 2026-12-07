-- Prove2me | Theorems.hex_ca.hex_a7.Thm_UpperTheory_V_K_reduction
-- name    : UpperTheory.V.K.reduction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:53.740085+00:00
-- url     : https://prove2.me/theorems/caa777b8-8fa7-577e-b554-c7458f7fc101
-- title:
--   K: reduction
-- statement:
--   The K construction uses the reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/Reduction.lean#L45-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/Reduction.lean#L45-L77

import Definitions.hex_37.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_CardRed
import Definitions.hex_8b.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TensCard
import Definitions.hex_96.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ChiTriv
import Definitions.hex_24.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ShaDualCard
import Definitions.hex_11.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ShaZmCard
import Definitions.hex_bd.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_CardH2QuotientLeSha
import Definitions.hex_e3.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_PrimeLe
import Definitions.hex_b4.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumGens
import Definitions.hex_23.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumT
import Definitions.hex_2e.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumFin
import Definitions.hex_68.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Reduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology GlobalTheory.TateLimit
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.K
variable (hP : GlobalTheory.Published.PoitouTateDuality) (hF : LocalFinitenessK) (hT : LocalTateDualityK)
  {l : ℕ} [Fact l.Prime] {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
  (D : LData L Ω l) (hL : IsTotallyComplex L) (hμ : HasMuQ l L)
include hP hF hT hL hμ

theorem UpperTheory.V.K.reduction (hK : KBridge) (e : ℕ) (he : 1 ≤ e) [Finite (torsHGL L (4 * e + 4) (2 * e))] :
    Finite (H2 (zlTw D ((e : ℤ) + 1))) ∧
      Real.log (Nat.card (H2 (zlTw D ((e : ℤ) + 1)))) ≤
        4 * (Module.finrank ℚ L : ℝ) * Real.log (2 * ((discr L).natAbs : ℝ)) * ((2 * (e : ℝ)) * (2 * (e : ℝ) + 3)) *
          Real.log ((Module.finrank ℚ L : ℝ) + 1) + Real.log (Nat.card (torsHGL L (4 * e + 4) (2 * e))) := by sorry
