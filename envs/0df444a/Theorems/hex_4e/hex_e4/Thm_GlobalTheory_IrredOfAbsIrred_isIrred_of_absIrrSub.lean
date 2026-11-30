-- Prove2me | Theorems.hex_4e.hex_e4.Thm_GlobalTheory_IrredOfAbsIrred_isIrred_of_absIrrSub
-- name    : GlobalTheory.IrredOfAbsIrred.isIrred_of_absIrrSub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:51.251256+00:00
-- url     : https://prove2.me/theorems/4ee43bd2-6e39-5a59-808f-fbaa6bc30ec0
-- title:
--   Irred Of Abs Irred: is Irred of abs Irr Sub
-- statement:
--   The Irred Of Abs Irred construction uses the is Irred of abs Irr Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsIrredOfAbsIrr.lean#L8-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsIrredOfAbsIrr.lean#L8-L72

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_0e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrredOfAbsIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.IrredOfAbsIrred

theorem GlobalTheory.IrredOfAbsIrred.isIrred_of_absIrrSub :
    ∀ {k Γ : Type} [Field k] [Group Γ] {a : ℕ} (ρ : Γ →* GL (Fin a) k), AbsIrrSub ρ ⊤ → GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.IsIrred (matRep ((Units.coeHom _).comp ρ)) := by sorry
