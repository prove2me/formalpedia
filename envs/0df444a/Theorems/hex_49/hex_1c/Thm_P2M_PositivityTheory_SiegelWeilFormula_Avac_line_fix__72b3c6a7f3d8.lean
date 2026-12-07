-- Prove2me | Theorems.hex_49.hex_1c.Thm_P2M_PositivityTheory_SiegelWeilFormula_Avac_line_fix__72b3c6a7f3d8
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Avac_line_fix__72b3c6a7f3d8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:39:46.627128+00:00
-- url     : https://prove2.me/theorems/491cff1f-acdf-5af4-9873-caf4e2cd6567
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Avac line fix  72b3c6a7f3d8: P2 M Positivity Theory Siegel Weil Formula Avac line fix  72b3c6a7f3d8
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Avac line fix  72b3c6a7f3d8 construction uses the P2 M Positivity Theory Siegel Weil Formula Avac line fix  72b3c6a7f3d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/IwaLine.lean#L181-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/IwaLine.lean#L181-L210

import Definitions.hex_64.hex_2c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_ParabolicThetaScalar
import Definitions.hex_f0.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_SiegelMultOf
import Definitions.hex_19.hex_d8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IwaLine
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem P2M_PositivityTheory_SiegelWeilFormula_Avac_line_fix__72b3c6a7f3d8 {d : SD σ} (i₀ : Fin d.n) (x : d.G) : ∃ (p k : d.G) (lam : (AE F E)ˣ), k ∈ d.K ∧ x = p * k ∧
    ∀ a, inFrame d.b p a (Sum.inl i₀) = if a = Sum.inl i₀ then (lam : AE F E) else 0 := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Avac».«line_fix'» := P2M_PositivityTheory_SiegelWeilFormula_Avac_line_fix__72b3c6a7f3d8
