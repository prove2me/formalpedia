-- Prove2me | Theorems.hex_77.hex_af.Thm_Formalism_L2_Col_twAn_chArg_term
-- name    : Formalism.L2.Col.twAn_chArg_term
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:20:44.087993+00:00
-- url     : https://prove2.me/theorems/77af1f80-55a9-5582-872e-6c902edc3d8f
-- title:
--   Col: tw An ch Arg term
-- statement:
--   The Col construction uses the tw An ch Arg term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L263-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L263-L279

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem Formalism.L2.Col.twAn_chArg_term {n' c' n c : ℕ} (x : (Fin (n' + c') → E) →ₗ[E] (Fin (n + c) → E)) (i : ℕ) :
    Loc.atN (x (Loc.eN E (n' + c') (n' + i + 1))) (n + i) =
      if h : n' + i + 1 < n' + c' ∧ n + i < n + c then x (Pi.single ⟨n' + i + 1, h.1⟩ 1) ⟨n + i, h.2⟩ else 0 := by sorry
