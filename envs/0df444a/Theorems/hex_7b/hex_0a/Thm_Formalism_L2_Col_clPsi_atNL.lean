-- Prove2me | Theorems.hex_7b.hex_0a.Thm_Formalism_L2_Col_clPsi_atNL
-- name    : Formalism.L2.Col.clPsi_atNL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:36:37.172122+00:00
-- url     : https://prove2.me/theorems/7b0a49d7-f402-5132-af04-488302870ba9
-- title:
--   Col: cl Psi at NL
-- statement:
--   The Col construction uses the cl Psi at NL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPsi.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPsi.lean#L26-L34

import Definitions.hex_f8.hex_86.Def_Formalism_LocalToGlobal_Columns_ChainLawXi
import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.clPsi_atNL {n c : ℕ} (κ : Sp E n ≃ₗ[E] Sp E n) (v : Sp E (n + c)) :
    atNL E (n + c) n (clL_ext c κ v) = atNL E (n + c) n v := by sorry
