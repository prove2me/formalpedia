-- Prove2me | Theorems.hex_b7.hex_d4.Thm_GlobalTheory_CompanionTheory_IwaDbl_FrameCore_keepsDiag_of_frame
-- name    : GlobalTheory.CompanionTheory.IwaDbl.FrameCore.keepsDiag_of_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T00:20:33.122576+00:00
-- url     : https://prove2.me/theorems/b7d4b44b-8f63-52f6-b8e5-e9353f35523a
-- title:
--   Frame Core: keeps Diag of frame
-- statement:
--   The Frame Core construction uses the keeps Diag of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/HasIwasawaOfFrame.lean#L81-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/HasIwasawaOfFrame.lean#L81-L112

import Mathlib
import Definitions.hex_9e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocGram
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_07.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_CharacterAugmentationSubspaceQuotientActionTop
import Definitions.hex_d5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ExistsBasisCols
import Definitions.hex_e9.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HasIwasawaOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaDbl GlobalTheory.CompanionTheory.IwaDbl.FrameCore
open Matrix GlobalTheory.WeilM GlobalTheory.CompanionTheory.VacLoc
variable {S : Type} [CommRing S]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.IwaDbl.FrameCore.keepsDiag_of_frame {n : ℕ} (G : GL (Fin (n + n)) S) (b : GL (Fin n) S) (Y : GL (Fin (n + n)) S)
    (t : Matrix (Fin n) (Fin n) S)
    (hY : Y.1.submatrix finSumFinEquiv finSumFinEquiv * diagCols (E := S) (Fin n) =
      ((blkGL finSumFinEquiv (b, b))⁻¹ * G⁻¹ * blkGL finSumFinEquiv (b, b)).1.submatrix finSumFinEquiv finSumFinEquiv *
        diagCols (E := S) (Fin n) * t) :
    KeepsDiag finSumFinEquiv (G * (blkGL finSumFinEquiv (b, b) * Y * (blkGL finSumFinEquiv (b, b))⁻¹)).1 := by sorry
