-- Prove2me | Theorems.hex_c1.hex_90.Thm_Formalism_MainNotions_BridgeLemma_scal_step
-- name    : Formalism.MainNotions.BridgeLemma.scal_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:03:57.911187+00:00
-- url     : https://prove2.me/theorems/c1900007-43a5-5d09-ae0f-f3c75f129d46
-- title:
--   Bridge Lemma: scal step
-- statement:
--   The Bridge Lemma construction uses the scal step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/IdScal.lean#L139-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/IdScal.lean#L139-L204

import Definitions.hex_18.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
import Definitions.hex_52.hex_b0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdScal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}

theorem Formalism.MainNotions.BridgeLemma.scal_step (K : Type) [Field K] [Algebra K E] (F F' : FlagG S r T)
    (htr : ∀ x : E, algebraMap K E (Algebra.trace K E x) = x + star x)
    (hXa : ∀ j, F'.Xa j = F.Xa j) (hrel : Relevant K F F')
    (cs : Fin (r + 1) → E) (hcs : ∀ p, F'.fvec p - cs p • F.fvec p ∈ F.Xa p.val)
    (hfn : ∀ i : Fin r, F.fvec i.succ ∉ F.Xa (i.val + 1)) (i : Fin r) : cs i.succ = cs i.castSucc := by sorry
