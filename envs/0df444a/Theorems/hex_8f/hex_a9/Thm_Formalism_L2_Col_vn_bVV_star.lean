-- Prove2me | Theorems.hex_8f.hex_a9.Thm_Formalism_L2_Col_vn_bVV_star
-- name    : Formalism.L2.Col.vn_bVV_star
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:44:29.550681+00:00
-- url     : https://prove2.me/theorems/8fa9c5a3-95a1-502d-99d0-126086e6ed64
-- title:
--   Col: vn b VV star
-- statement:
--   The Col construction uses the vn b VV star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValNorm.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValNorm.lean#L25-L30

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_97.hex_c1.Def_Formalism_LocalToGlobal_Columns_TiedValNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E K : Type} [Field E] [Field K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.vn_bVV_star (lam : ι → DomWeight n) (s : K →+* ℂ) (i : VVIdx lam) (m : ι × Fin n × Fin n →₀ ℕ) :
    s (star ((bVV K lam i).1.coeff m)) = star (s ((bVV K lam i).1.coeff m)) := by sorry
