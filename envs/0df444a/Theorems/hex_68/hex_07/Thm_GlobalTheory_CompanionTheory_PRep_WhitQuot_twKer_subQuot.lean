-- Prove2me | Theorems.hex_68.hex_07.Thm_GlobalTheory_CompanionTheory_PRep_WhitQuot_twKer_subQuot
-- name    : GlobalTheory.CompanionTheory.PRep.WhitQuot.twKer_subQuot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:44:55.593511+00:00
-- url     : https://prove2.me/theorems/68071e1a-5e8f-5478-9ce0-80bfd43a5d20
-- title:
--   Whit Quot: tw Ker sub Quot
-- statement:
--   The Whit Quot construction uses the tw Ker sub Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GenericSubquotientIffWhittakerQuotient.lean#L14-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GenericSubquotientIffWhittakerQuotient.lean#L14-L36

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_7c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwKerWhitCharReflect
import Definitions.hex_1e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericSubquotientIffWhittakerQuotient
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PRep GlobalTheory.CompanionTheory.PRep.WhitQuot
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.PRep.WhitQuot.twKer_subQuot {ρ : Representation ℂ G V} (A B : Subrepresentation ρ) (U : Subgroup G) (χ : U →* ℂˣ) :
    twKer (subQuot A B) U χ =
      (twKer A.toRepresentation U χ).map (B.toSubmodule.comap A.toSubmodule.subtype).mkQ := by sorry
