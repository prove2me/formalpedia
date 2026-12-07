-- Prove2me | Theorems.hex_5a.hex_ab.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_Q_mulVec_col_cd2369aefed7
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_Q_mulVec_col_cd2369aefed7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:59.248054+00:00
-- url     : https://prove2.me/theorems/5aab8355-5c48-5103-a481-d5bd098642e6
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit Q mul Vec col cd2369aefed7: P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit Q mul Vec col cd2369aefed7
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit Q mul Vec col cd2369aefed7 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit Q mul Vec col cd2369aefed7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianPartLeLevi.lean#L203-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianPartLeLevi.lean#L203-L210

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_Q_mulVec_col_cd2369aefed7 (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) (I : Set (Fin r))
    {C : Matrix (Fin n) (Fin r) E} (hC : P σ J X Y I * C = C * diagonal (ind I : Fin r → E)) {i : Fin r} (hi : i ∈ I) :
    adMat F (P σ J X Y I) *ᵥ (adMat F C)ᵀ i = (adMat F C)ᵀ i := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«USplit».«Q_mulVec_col» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_Q_mulVec_col_cd2369aefed7
