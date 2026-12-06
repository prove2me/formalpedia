-- Prove2me | Theorems.hex_c3.hex_de.Thm_PositivityTheory_SiegelWeilFormula_Avac_peel
-- name    : PositivityTheory.SiegelWeilFormula.Avac.peel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:16:20.531008+00:00
-- url     : https://prove2.me/theorems/c3de3e47-c5d2-5d06-8e6e-10630169705c
-- title:
--   Avac: peel
-- statement:
--   The Avac construction uses the peel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/CwInvIota.lean#L64-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/CwInvIota.lean#L64-L96

import Definitions.hex_4c.hex_de.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_SchwartzOfConstantPolynomialOne
import Definitions.hex_51.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_CwInvIota
import Theorems.hex_d6.hex_16.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_cw_mul
import Theorems.hex_bb.hex_99.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_cw_one
import Theorems.hex_d2.hex_0d.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_form_w
import Theorems.hex_a5.hex_1a.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_inFrame_mul
import Theorems.hex_51.hex_d5.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_inFrame_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics (mkGR inFrame_mul inFrame_one cw_mul cw_one form_w)
variable {d : SD σ}

theorem PositivityTheory.SiegelWeilFormula.Avac.peel (hO : LocOpEx) (hI : LocInst) (hA : FinAct) (R : RD d) (S : Finset (InfinitePlace F)) :
    ∀ k : d.G, (∀ w ∈ S, d.cw w (inFrame d.b k) * (d.cw w (inFrame d.b k))ᴴ = 1) →
      (∀ w ∉ S, d.cw w (inFrame d.b k) = 1) → ∀ g ∈ SB (Fin d.m × Fin d.n × Fin 2 → Af F), ∀ Φ ∈ d.sch,
        d.T Φ = vg R g → ∃ g' ∈ SB (Fin d.m × Fin d.n × Fin 2 → Af F), d.T (d.om k Φ) = vg R g' := by sorry
