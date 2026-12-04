-- Prove2me | Theorems.hex_b1.hex_64.Thm_GroundTheory_PAdicHodge_map_homogEval
-- name    : GroundTheory.PAdicHodge.map_homogEval
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:31:53.724583+00:00
-- url     : https://prove2.me/theorems/b164bf5c-06a8-5f55-ad00-aff48d942f10
-- title:
--   PAdic Hodge: map homog Eval
-- statement:
--   The PAdic Hodge construction uses the map homog Eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemmaInvariants.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemmaInvariants.lean#L85-L88

import Mathlib
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
variable {R S T L : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing L]

theorem GroundTheory.PAdicHodge.map_homogEval {A : Type*} [CommRing A] (f : A →+* S) (P : A[X]) (y s : S) (g : S →+* T)
    (f' : A →+* T) (hf : ∀ a, g (f a) = f' a) :
    g (homogEval f P y s) = homogEval f' P (g y) (g s) := by sorry
