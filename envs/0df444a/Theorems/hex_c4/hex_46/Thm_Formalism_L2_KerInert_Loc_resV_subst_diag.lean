-- Prove2me | Theorems.hex_c4.hex_46.Thm_Formalism_L2_KerInert_Loc_resV_subst_diag
-- name    : Formalism.L2.KerInert.Loc.resV_subst_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:12:33.848113+00:00
-- url     : https://prove2.me/theorems/c446665b-220e-5f4d-b4aa-f94b32ac0737
-- title:
--   Loc: res V subst diag
-- statement:
--   The Loc construction uses the res V subst diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L166-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L166-L178

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {ι κ R : Type} [CommRing R]

theorem Formalism.L2.KerInert.Loc.resV_subst_diag [Finite ι] {f : κ → ι} (hf : Function.Injective f) {a : ι → MvPowerSeries ι R}
    (ha : MvPowerSeries.HasSubst a) {a' : κ → MvPowerSeries κ R} (ha' : MvPowerSeries.HasSubst a')
    (h1 : ∀ k, resV f (a (f k)) = a' k) (h0 : ∀ i, (∀ k, f k ≠ i) → resV f (a i) = 0)
    (g : MvPowerSeries ι R) :
    resV f (MvPowerSeries.subst a g) = MvPowerSeries.subst a' (resV f g) := by sorry
