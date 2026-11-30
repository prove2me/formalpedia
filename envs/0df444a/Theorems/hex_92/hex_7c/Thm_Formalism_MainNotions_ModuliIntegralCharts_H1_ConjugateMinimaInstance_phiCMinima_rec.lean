-- Prove2me | Theorems.hex_92.hex_7c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ConjugateMinimaInstance_phiCMinima_rec
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance.phiCMinima_rec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:18:05.582399+00:00
-- url     : https://prove2.me/theorems/927ce0c7-4f35-564d-b0c6-f2a375794d6e
-- title:
--   Conjugate Minima Instance: phi CMinima rec
-- statement:
--   The Conjugate Minima Instance construction uses the phi CMinima rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ConjugateMinimaInstance.lean#L113-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ConjugateMinimaInstance.lean#L113-L131

import Definitions.hex_f3.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCSpan
import Definitions.hex_80.hex_58.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinima
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance
open NumberField Formalism.MainNotions.ModuliIntegralCharts Formalism.BasicNotions

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance.phiCMinima_rec {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : WeightAlgebra.PJ D B P j) (hj : j < D.R.m)
    (la : IsDedekindDomain.HeightOneSpectrum (𝓞 B.KO)) (y : X.Pt la) :
    ∃ v : Fin (Module.finrank ℤ ((P.loc X.dat (WeightAlgebra.resCh la)).Ylat (X.pt66 la y))) →
        (P.loc X.dat (WeightAlgebra.resCh la)).Ylat (X.pt66 la y), LinearIndependent ℤ v ∧
      ∀ i, (eWL B.KO la : ℝ) * ((P.loc X.dat (WeightAlgebra.resCh la)).be (X.pt66 la y) (v i) (v i) / 2) ≤
        (|(NumberField.discr D.host.E : ℝ)| ^ ((2 : ℝ) / Module.finrank ℚ D.host.E)) /
            (2 * Module.finrank ℚ D.host.E) *
          (Module.finrank ℤ ((P.loc X.dat (WeightAlgebra.resCh la)).Ylat (X.pt66 la y)) : ℝ) ^ 2 * X.phiC la y := by sorry
