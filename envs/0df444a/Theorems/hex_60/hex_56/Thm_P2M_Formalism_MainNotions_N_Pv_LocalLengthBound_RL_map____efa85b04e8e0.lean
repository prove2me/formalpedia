-- Prove2me | Theorems.hex_60.hex_56.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_map____efa85b04e8e0
-- name    : P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_map____efa85b04e8e0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:29:19.039596+00:00
-- url     : https://prove2.me/theorems/60569c9a-7be9-5222-9786-e51546b4f3af
-- title:
--   P2 M Formalism Main Notions N Pv Local Length Bound RL map    efa85b04e8e0: P2 M Formalism Main Notions N Pv Local Length Bound RL map    efa85b04e8e0
-- statement:
--   The P2 M Formalism Main Notions N Pv Local Length Bound RL map    efa85b04e8e0 construction uses the P2 M Formalism Main Notions N Pv Local Length Bound RL map    efa85b04e8e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/Pi0PowSmulInjective.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/Pi0PowSmulInjective.lean#L29-L29

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Definitions.hex_3e.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_Pi0PowSmulInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.RL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)

theorem P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_map____efa85b04e8e0 (x : W.DD T₁) : W.map F (W.γ T₁ x) = W.γ T₂ (W.map F x) := by sorry

alias «Formalism».«MainNotions».«N».«Pv».«LocalLengthBound».«RL».«map_γ'» := P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_map____efa85b04e8e0
