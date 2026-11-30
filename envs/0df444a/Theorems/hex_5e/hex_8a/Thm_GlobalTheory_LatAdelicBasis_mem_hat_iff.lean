-- Prove2me | Theorems.hex_5e.hex_8a.Thm_GlobalTheory_LatAdelicBasis_mem_hat_iff
-- name    : GlobalTheory.LatAdelicBasis.mem_hat_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:19:22.948213+00:00
-- url     : https://prove2.me/theorems/5e8adbbc-2ed9-59b6-b666-2a80f83fa78d
-- title:
--   Lat Adelic Basis: mem hat iff
-- statement:
--   The Lat Adelic Basis construction uses the mem hat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeBasisHermitianSpace.lean#L147-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeBasisHermitianSpace.lean#L147-L223

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_c8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPrincipalIdealRingLoc
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_5d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatMulIntegral
import Definitions.hex_61.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpace
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatAdelicBasis
open NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LatAdelicBasis.mem_hat_iff {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (z : Fin n → GlobalTheory.AdLat.RA F E) :
    z ∈ GlobalTheory.AdLat.hat F (L : Set (Fin n → E)) ↔
      (fun i => Algebra.TensorProduct.comm F (FiniteAdeleRing (𝓞 F) F) E (z i)) ∈
        Submodule.span (Formalism.L2.Herm.intAf F E)
          ((fun x : Fin n → E => fun i =>
            (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[F] FiniteAdeleRing (𝓞 F) F) (x i)) ''
            (L : Set (Fin n → E))) := by sorry
