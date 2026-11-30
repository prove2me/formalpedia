-- Prove2me | Theorems.hex_69.hex_c7.Thm_Formalism_L2_Pj_CurveLoc_loc_of_bir
-- name    : Formalism.L2.Pj.CurveLoc.loc_of_bir
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:54:59.345156+00:00
-- url     : https://prove2.me/theorems/69c7f9ed-1d04-479d-ae92-7f7c22f8a9a3
-- title:
--   Curve Loc: loc of bir
-- statement:
--   The Curve Loc construction uses the loc of bir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveLoc.lean#L219-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveLoc.lean#L219-L255

import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_5a.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveCountA
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
open Formalism.L2.Pj.CurveLoc
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ) {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
variable {Ω : Type} [Field Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω)

theorem Formalism.L2.Pj.CurveLoc.loc_of_bir (hB : BirAt X N w gF) (hC : CountQAt X la N w gF) (r : RZs X la N Ω gF w) :
    ∃ a p : ↥(Frac0 X la w), (∀ 𝔮 : Ideal ↥(Frac0 X la w), 𝔮.IsPrime → Jid X la w ≤ 𝔮 →
      RingHom.ker (phiZ X la N Ω gF w) ≤ 𝔮 → p ∉ 𝔮) ∧ phiZ X la N Ω gF w p * r = phiZ X la N Ω gF w a := by sorry
