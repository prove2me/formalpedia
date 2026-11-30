-- Prove2me | Theorems.hex_bc.hex_00.Thm_Formalism_MainNotions_GlobalTheoryTheory_JGD_sig_reindex
-- name    : Formalism.MainNotions.GlobalTheoryTheory.JGD.sig_reindex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:01:43.334693+00:00
-- url     : https://prove2.me/theorems/bc00b2a7-8ed7-5404-a50e-3d5110976ec5
-- title:
--   JGD: sig reindex
-- statement:
--   The JGD construction uses the sig reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L476-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L476-L485

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JGD
open Matrix NumberField
variable {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.GlobalTheoryTheory.JGD.sig_reindex {n' : Type} [Fintype n'] [DecidableEq n'] (J : Matrix n n ℂ) (f : n ≃ n')
    {p q p' q' : ℕ} (hp : p = p') (hq : q = q') (h : Formalism.UG.HasSignature J p q) :
    Formalism.UG.HasSignature (J.reindex f f) p' q' := by sorry
