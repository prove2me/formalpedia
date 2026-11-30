-- Prove2me | Theorems.hex_73.hex_3f.Thm_Formalism_L2_Pj_pos_factor
-- name    : Formalism.L2.Pj.pos_factor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:48:04.388139+00:00
-- url     : https://prove2.me/theorems/733f350a-6ef4-563d-b630-9e6ff626714d
-- title:
--   Pj: pos factor
-- statement:
--   The Pj construction uses the pos factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PtOfSPf.lean#L17-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PtOfSPf.lean#L17-L55

import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSInst
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Definitions.hex_f3.hex_dc.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveUnit
import Definitions.hex_d2.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPfBC
import Definitions.hex_1e.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct

theorem Formalism.L2.Pj.pos_factor {K' Fr R L : Type} [Field K'] [CommRing Fr] [CommRing R] [Field L] [Algebra K' Fr] [Algebra K' R]
    [Algebra K' L] (φZ : Fr →ₐ[K'] R) (ψ : Fr →ₐ[K'] L) (hker : ∀ f, φZ f = 0 → ψ f = 0)
    (hloc : ∀ r, ∃ a p, ψ p ≠ 0 ∧ φZ p * r = φZ a) : ∃ χ : R →ₐ[K'] L, ∀ f, χ (φZ f) = ψ f := by sorry
