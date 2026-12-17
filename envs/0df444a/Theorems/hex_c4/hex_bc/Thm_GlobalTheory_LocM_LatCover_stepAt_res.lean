-- Prove2me | Theorems.hex_c4.hex_bc.Thm_GlobalTheory_LocM_LatCover_stepAt_res
-- name    : GlobalTheory.LocM.LatCover.stepAt_res
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:38:26.601118+00:00
-- url     : https://prove2.me/theorems/c4bcf42d-7e45-57fe-a48f-c226047f262b
-- title:
--   Lat Cover: step At res
-- statement:
--   The Lat Cover construction uses the step At res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasLatFlagsOfAllSteps.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasLatFlagsOfAllSteps.lean#L19-L25

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHold
import Definitions.hex_76.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFrames
import Definitions.hex_d9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMapUnique
import Definitions.hex_4c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepAt
import Definitions.hex_a3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepFrameFiberStatement
import Definitions.hex_10.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeFrameFiberRankStatement
import Definitions.hex_60.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeFrameFiberBasisStatement
import Definitions.hex_61.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeFrameFiberInjectiveStatement
import Definitions.hex_b6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatFlagsOfAllSteps
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open GlobalTheory.LocM.MapComp
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.LatCover

theorem GlobalTheory.LocM.LatCover.stepAt_res : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p) (Z B : Mdl Y i₀) (g : Z.X ⟶ B.X) (L : Lat B) (σ : E →+* ℂ) (r : ℕ) (U U' : Z.X.Opens) (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (hle : U' ≤ U) (V : B.X.Opens) (n : ℕ) (m : Fin n → Γ(L.N.toMod, V)) (a : GL (Fin n) Γ(Z.X, U)), LatCover.StepAt Z B g L σ r hU m a → LatCover.StepAt Z B g L σ r hU' m (Matrix.GeneralLinearGroup.map (Z.X.presheaf.map (homOfLE hle).op).hom a) := by sorry
