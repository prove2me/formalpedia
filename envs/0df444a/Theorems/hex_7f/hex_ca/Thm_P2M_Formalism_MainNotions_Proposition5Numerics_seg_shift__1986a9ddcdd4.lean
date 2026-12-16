-- Prove2me | Theorems.hex_7f.hex_ca.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_seg_shift__1986a9ddcdd4
-- name    : P2M_Formalism_MainNotions_Proposition5Numerics_seg_shift__1986a9ddcdd4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:58:53.809358+00:00
-- url     : https://prove2.me/theorems/7fcacef4-72ab-5a99-8464-db3506d5977c
-- title:
--   P2 M Formalism Main Notions Proposition5 Numerics seg shift  1986a9ddcdd4: P2 M Formalism Main Notions Proposition5 Numerics seg shift  1986a9ddcdd4
-- statement:
--   The P2 M Formalism Main Notions Proposition5 Numerics seg shift  1986a9ddcdd4 construction uses the P2 M Formalism Main Notions Proposition5 Numerics seg shift  1986a9ddcdd4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembAlgF.lean#L39-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembAlgF.lean#L39-L65

import Definitions.hex_18.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembTop
import Definitions.hex_b4.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Imports
import Definitions.hex_37.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembAlgF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} [NeZero J]

theorem P2M_Formalism_MainNotions_Proposition5Numerics_seg_shift__1986a9ddcdd4 (hV : Fr.Valid L₁ N₁) (hJ : J = Fr.J) (j : ZMod J) :
    ∃ s : ℤ, (s = 0 ∨ s = n') ∧
      ∀ i, Fr.fr (segZ j + 1) i = Fr.fr (segZ (j + 1)) i + s ∧ Fr.fr (segZ j) i = Fr.fr (segZ (j + 1) - 1) i + s := by sorry

alias «Formalism».«MainNotions».«Proposition5Numerics».«seg_shift'» := P2M_Formalism_MainNotions_Proposition5Numerics_seg_shift__1986a9ddcdd4
