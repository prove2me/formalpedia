-- Prove2me | Theorems.hex_48.hex_ec.Thm_Formalism_L2_Col_GSD_rho_eq_of_fixed
-- name    : Formalism.L2.Col.GSD.rho_eq_of_fixed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:49:05.771269+00:00
-- url     : https://prove2.me/theorems/48ec29d9-5883-5825-9a12-75285642139e
-- title:
--   GSD: rho eq of fixed
-- statement:
--   The GSD construction uses the rho eq of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsRank.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsRank.lean#L22-L26

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
variable {S}

theorem Formalism.L2.Col.GSD.rho_eq_of_fixed {d : S.D} {v : S.V} (hv : ∀ g : S.G, g • d = d → S.ρ g v = v) {g₁ g₂ : S.G}
    (e : g₁ • d = g₂ • d) : S.ρ g₁ v = S.ρ g₂ v := by sorry
