-- Prove2me | Theorems.hex_79.hex_d6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_onPart_mul_fix_a0a26bab3f55
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_onPart_mul_fix_a0a26bab3f55
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:23:32.946123+00:00
-- url     : https://prove2.me/theorems/79d61599-aa51-5ba3-b554-4552f808aa04
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit on Part mul fix a0a26bab3f55: P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit on Part mul fix a0a26bab3f55
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit on Part mul fix a0a26bab3f55 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit on Part mul fix a0a26bab3f55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianPartLeLevi.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianPartLeLevi.lean#L39-L41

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
variable {A : Type} [CommRing A] {n r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_onPart_mul_fix_a0a26bab3f55 {m : ℕ} {Q G : Matrix (Fin n) (Fin n) A} {Z : Matrix (Fin n) (Fin m) A} (h : Q * Z = Z) :
    onPart Q G * Z = G * Z := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«USplit».«onPart_mul_fix» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_onPart_mul_fix_a0a26bab3f55
