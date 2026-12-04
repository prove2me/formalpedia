-- Prove2me | Theorems.hex_64.hex_ab.Thm_GlobalTheory_Mem_Col2_ChartLevel_isPtOf_mul
-- name    : GlobalTheory.Mem.Col2.ChartLevel.isPtOf_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:18:26.867751+00:00
-- url     : https://prove2.me/theorems/64ab1741-ff57-5424-bb28-61c4bb81443d
-- title:
--   Chart Level: is Pt Of mul
-- statement:
--   The Chart Level construction uses the is Pt Of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValLtOfRedM.lean#L375-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValLtOfRedM.lean#L375-L405

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValLtOfRedM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ChartLevel
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.UG.P Formalism.L2.Forms Matrix
open scoped TensorProduct
open Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Chr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {gp : Fin 2 → ℕ}
variable [StarRing E] {hc : CMData F E} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Mem.Col2.ChartLevel.isPtOf_mul (hQ : Q = ∅) {g k : GL (Fin n) (AfE F E)} {p : DecoF E n ST SG Q} (h : IsPtOf hc g p)
    (hu : k ∈ Formalism.L2.Herm.UstdAf hc n) (h1 : ∀ a b, k.1 a b ∈ RInt F E) (h2 : ∀ a b, (k⁻¹).1 a b ∈ RInt F E)
    (h3 : ∀ P a b, Valued.v (adAt F P (((k⁻¹).1 - 1) a b)) < 1) : IsPtOf hc (g * k) p := by sorry
