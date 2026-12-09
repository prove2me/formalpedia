-- Prove2me | Theorems.hex_7e.hex_ed.Thm_Formalism_L2_Col_unipotentExtension_add_sub
-- name    : Formalism.L2.Col.unipotentExtension_add_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:20:48.969016+00:00
-- url     : https://prove2.me/theorems/7eed6939-d0d7-503a-bff7-92e7ec529759
-- title:
--   Col: unipotent Extension add sub
-- statement:
--   The Col construction uses the unipotent Extension add sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L200-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L200-L215

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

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

theorem Formalism.L2.Col.unipotentExtension_add_sub {n' c' n c : ℕ} (xj z : (Fin n' → E) →ₗ[E] (Fin n → E)) (t : Loc.FC n' c' n c → E)
    (s : Fin (n' + c')) (l : Fin (n + c)) :
    Loc.xx1 (xj + z) t (Pi.single s 1) l - Loc.xx1 xj t (Pi.single s 1) l =
      if hs : s.1 < n' then (if hl : l.1 < n then z (Pi.single ⟨s.1, hs⟩ 1) ⟨l.1, hl⟩ else 0) else 0 := by sorry
