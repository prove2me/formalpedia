-- Prove2me | Theorems.hex_61.hex_9c.Thm_PositivityTheory_RSHS_LocalComponentGL_generic_unitarisable
-- name    : PositivityTheory.RSHS.LocalComponentGL.generic_unitarisable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:49:20.202142+00:00
-- url     : https://prove2.me/theorems/619c26b3-e2de-5763-9abb-87e359e37c6d
-- title:
--   Local Component GL: generic unitarisable
-- statement:
--   The Local Component GL construction uses the generic unitarisable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/ResidualSpectrumHilbertSum/ResidualSpectrumTensors/LocalComponentGL.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/ResidualSpectrumHilbertSum/ResidualSpectrumTensors/LocalComponentGL.lean#L32-L42

import Mathlib
import Definitions.hex_6e.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_Development
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_12.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteSpectrumGLTwoOfCuspidalSpectrum_fe97da3f31f7b8b0
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitaris
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_7e.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericCommutationOfReorder
import Definitions.hex_44.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_LocalComponentGL
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CuspRep.CuspidalL2GL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.RSHS PositivityTheory.RSHS.LocalComponentGL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.RSHS.LocalComponentGL.generic_unitarisable {a : ℕ} {π : CuspSub E a} (hu : π.IsUnitary) (hn : IsNormalised π)
    {w : HeightOneSpectrum (𝓞 E)} {σ : SmIrr (GL (Fin a) (w.adicCompletion E))} (hσ : π.IsLocComp w σ) :
    GlobalTheory.LocGL.IsGeneric (GlobalTheory.LocGL.IrrGL.of σ.ρ σ.smooth σ.irred).rep ∧
      GlobalTheory.SmGL.IsUnitarisable (GlobalTheory.LocGL.IrrGL.of σ.ρ σ.smooth σ.irred).rep := by sorry
