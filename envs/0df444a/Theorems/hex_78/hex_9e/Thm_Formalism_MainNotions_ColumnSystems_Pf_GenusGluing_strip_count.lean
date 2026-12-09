-- Prove2me | Theorems.hex_78.hex_9e.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_strip_count
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.strip_count
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:00:51.879685+00:00
-- url     : https://prove2.me/theorems/789e5554-a7eb-5645-ae6f-657be207cbb3
-- title:
--   Genus Gluing: strip count
-- statement:
--   The Genus Gluing construction uses the strip count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXCnt.lean#L10-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXCnt.lean#L10-L47

import Definitions.hex_b8.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsDef
import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Definitions.hex_3d.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXCnt
import Theorems.hex_3f.hex_4f.Thm_Formalism_MainNotions_G_Joints_strip_count

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.strip_count {n : ℕ} (nu mu : Fin n → ℤ) (b : ℕ) (h : HStrip nu mu b) (S : Finset ℤ)
    (hS : ∀ a c, nu a < c → c ≤ mu a → c ∈ S) :
    (S.filter fun c => colH nu c ≠ colH mu c).card = b := by sorry
