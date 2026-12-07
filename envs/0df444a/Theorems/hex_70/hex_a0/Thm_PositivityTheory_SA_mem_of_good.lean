-- Prove2me | Theorems.hex_70.hex_a0.Thm_PositivityTheory_SA_mem_of_good
-- name    : PositivityTheory.SA.mem_of_good
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:57:58.386748+00:00
-- url     : https://prove2.me/theorems/70a0143d-d983-5cfb-96c9-50a35fa56642
-- title:
--   SA: mem of good
-- statement:
--   The SA construction uses the mem of good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitaryDensity/EqTopOfLines.lean#L293-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitaryDensity/EqTopOfLines.lean#L293-L300

import Definitions.hex_76.hex_7c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_Cayley
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstOfGood
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
import Definitions.hex_b7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflectionsStatement
import Definitions.hex_8d.hex_ea.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_EqTopOfLines
import Theorems.hex_ab.hex_b0.Thm_GlobalTheory_ThK_Dbl_mem_of_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SA
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}

theorem PositivityTheory.SA.mem_of_good (hH : GlobalTheory.Published.HeckeLEntireAndNonzeroAtOne) (hc : IsCMExt F E σ) [IsGalois ℚ E] {X : Spc F E n}
    (hJ : IsHermND σ X.Jᵀ) (T : Finset (Pl F)) (L : Subgroup (UA σ X.J)) (hL : IsClosed (L : Set (UA σ X.J)))
    (hr : ratU σ X.J ≤ L) (hv : ∀ v ∉ T, SplitsFully E v → ∀ u ∈ UAt σ X (evFin F v), u ∈ L) (g : UA σ X.J) : g ∈ L := by sorry
