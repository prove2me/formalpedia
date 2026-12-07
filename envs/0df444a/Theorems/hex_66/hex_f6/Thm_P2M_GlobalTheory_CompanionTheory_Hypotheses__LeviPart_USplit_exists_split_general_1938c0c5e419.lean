-- Prove2me | Theorems.hex_66.hex_f6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_exists_split_general_1938c0c5e419
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_exists_split_general_1938c0c5e419
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:23:47.944125+00:00
-- url     : https://prove2.me/theorems/66f6ece6-8ef3-595a-9937-daedf1cc6b6b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit exists split general 1938c0c5e419: P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit exists split general 1938c0c5e419
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit exists split general 1938c0c5e419 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit exists split general 1938c0c5e419 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianPartLeLevi.lean#L316-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianPartLeLevi.lean#L316-L320

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_38.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianPartLeLevi
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.USplit
open GlobalTheory.CompanionTheory.LeviGen (prj prX prY onPart ind)
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_exists_split_general_1938c0c5e419 (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) (T : Finset (Fin r))
    (g : GAd σ J) (hg : g ∈ levi σ J X Y T) :
    ∃ mH ∈ uPart σ J X Y T, ∃ mo ∈ levi σ J X Y T, (∀ t ∈ uPart σ J X Y T, t * mo = mo * t) ∧ g = mH * mo := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«USplit».«exists_split_general» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_exists_split_general_1938c0c5e419
