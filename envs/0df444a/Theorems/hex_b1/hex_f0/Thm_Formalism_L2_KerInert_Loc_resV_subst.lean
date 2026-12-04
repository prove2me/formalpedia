-- Prove2me | Theorems.hex_b1.hex_f0.Thm_Formalism_L2_KerInert_Loc_resV_subst
-- name    : Formalism.L2.KerInert.Loc.resV_subst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:07:58.226027+00:00
-- url     : https://prove2.me/theorems/b1f06547-4a9d-5234-b66c-025d4b5a0d4b
-- title:
--   Loc: res V subst
-- statement:
--   The Loc construction uses the res V subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L158-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L158-L164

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

theorem Formalism.L2.KerInert.Loc.resV_subst [Finite ι] {σ : Type} {f : κ → ι} (hf : Function.Injective f) {a : σ → MvPowerSeries ι R}
    (ha : MvPowerSeries.HasSubst a) (g : MvPowerSeries σ R) :
    resV f (MvPowerSeries.subst a g) = MvPowerSeries.subst (fun s => resV f (a s)) g := by sorry
