-- Prove2me | Theorems.hex_89.hex_b7.Thm_UpperTheory_V_Pa_BC_aut_bc
-- name    : UpperTheory.V.Pa.BC.aut_bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:22:21.96815+00:00
-- url     : https://prove2.me/theorems/89b7a02b-93bb-5f33-b1b5-0210210b14bb
-- title:
--   BC: aut bc
-- statement:
--   The BC construction uses the aut bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/AutBc.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/AutBc.lean#L10-L27

import Definitions.hex_93.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_SinfRel
import Definitions.hex_af.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_TilLam
import Definitions.hex_27.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_SinfIso
import Definitions.hex_22.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_BaseBc
import Definitions.hex_42.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_RingBc
import Definitions.hex_ac.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_MapsBc
import Definitions.hex_77.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AutBc
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
open scoped TensorProduct

theorem UpperTheory.V.Pa.BC.aut_bc :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (n : ℕ) (O O' : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [Algebra ℤ_[l] O] [CommRing O'] [IsLocalRing O'] [Algebra ℤ_[l] O'] [Algebra O O'] [IsScalarTower ℤ_[l] O O'] [IsLocalHom (algebraMap O O')] [Module.Finite O O'] [Module.Free O O'] (r : Resid G0.frame O n) (r' : Resid G0.frame O' n) (B : Type) [CommRing B] [Algebra O B] [IsCO O B] [IsCO O' (Til O O' B)] (u : Pair r B) (u' : Pair r' (Til O O' B)) (J : Ideal B) (D : ℕ) (T : TWGrp G0) (_A : TWAut u J Empty D T), RBC r r' → u.Maps (Til.ι O O' B) u'.D u'.ψ → ∃ A' : TWAut u' (J.map (Til.ι O O' B)) Unit D T, A'.b.lam (MvPowerSeries.X (.inl ())) = Til.s O O' B := by sorry
