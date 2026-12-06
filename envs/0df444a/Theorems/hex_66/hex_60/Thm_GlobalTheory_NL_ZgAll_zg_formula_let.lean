-- Prove2me | Theorems.hex_66.hex_60.Thm_GlobalTheory_NL_ZgAll_zg_formula_let
-- name    : GlobalTheory.NL.ZgAll.zg_formula_let
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:18:44.374388+00:00
-- url     : https://prove2.me/theorems/66607277-6a48-5110-bba2-ed88d0dfa10f
-- title:
--   Zg All: zg formula let
-- statement:
--   The Zg All construction uses the zg formula let property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZgFormula.lean#L106-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZgFormula.lean#L106-L217

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
import Definitions.hex_5b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleComparisonPiWachLatticeClosedWeakStatement
import Definitions.hex_68.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZgFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.ZgAll
set_option maxHeartbeats 8000000

theorem GlobalTheory.NL.ZgAll.zg_formula_let : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (y z : W.DD T), z ∈ aN W T letπ → ∀ hyz : (y, z) ∈ W.divisibleCocycles T, ∃ zz : ↥W.GKs → W.DD T, (∀ g, zz g ∈ aN W T letπ) ∧ (∀ g, W.γ T (zz g) - zz g = W.γD T (W.resΓ g) z - z) ∧ ∀ b : TW (RW LL) T, TWmap (φRW LL) T b - b = E.jD T y → ∃ c : ↥(latticeCocycles (resLat T W.GKs)), Submodule.Quotient.mk c = W.cl T ⟨(y, z), hyz⟩ ∧ ∀ g : ↥W.GKs, ∃ t : ↥T.L.T, (t : T.V) = (c : ↥W.GKs → T.V) g ∧ (1 : RW LL) ⊗ₜ[↥(OL LL)] t = E.jD T (zz g) - (TWact ((D.locA l).gRW LL ((g : ↥(GK K)) : GQ l)) T g b - b) := by sorry
