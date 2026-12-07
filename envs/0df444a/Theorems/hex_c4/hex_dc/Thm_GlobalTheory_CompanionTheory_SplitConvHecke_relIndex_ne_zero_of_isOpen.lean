-- Prove2me | Theorems.hex_c4.hex_dc.Thm_GlobalTheory_CompanionTheory_SplitConvHecke_relIndex_ne_zero_of_isOpen
-- name    : GlobalTheory.CompanionTheory.SplitConvHecke.relIndex_ne_zero_of_isOpen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:25:23.853452+00:00
-- url     : https://prove2.me/theorems/c4dc352a-4dc7-5aa3-ac04-cdee93ef92f8
-- title:
--   Split Conv Hecke: rel Index ne zero of is Open
-- statement:
--   The Split Conv Hecke construction uses the rel Index ne zero of is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelIndexNeZeroOfIsOpen.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelIndexNeZeroOfIsOpen.lean#L10-L17

import Definitions.hex_0d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistBijective
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Definitions.hex_03.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexNeZeroOfIsOpen
import Theorems.hex_38.hex_f0.Thm_GlobalTheory_TwTrLin_relIndex_ne_zero_of_isOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT GlobalTheory.CompanionTheory.SplitConvTw
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitConvHecke

theorem GlobalTheory.CompanionTheory.SplitConvHecke.relIndex_ne_zero_of_isOpen {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (K L : Subgroup H) (hL : IsOpen (L : Set H)) (hK : IsCompact (K : Set H)) :
    L.relIndex K ≠ 0 := by sorry
