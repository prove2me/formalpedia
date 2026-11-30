-- Prove2me | Theorems.hex_da.hex_fa.Thm_Formalism_MainNotions_flipOneThree_Pf_two_letter_lattice_gauss_inverse
-- name    : Formalism.MainNotions.flipOneThree.Pf.two_letter_lattice_gauss_inverse
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:29:03.789611+00:00
-- url     : https://prove2.me/theorems/dafa9ae7-aabf-5e3b-a40d-79bb40861ae9
-- title:
--   Pf: two letter lattice gauss inverse
-- statement:
--   The Pf construction uses the two letter lattice gauss inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/TwoLetterLatticeGaussInverse.lean#L86-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/TwoLetterLatticeGaussInverse.lean#L86-L144

import Definitions.hex_4f.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TaIntOfRename
import Definitions.hex_3c.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TwoLetterLatticeGaussInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.CountingSumsFrames.Har4 Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.two_letter_lattice_gauss_inverse : TwoLetterLatticeGaussInverse := by sorry
