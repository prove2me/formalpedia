-- Prove2me | Theorems.hex_85.hex_9b.Thm_PositivityTheory_AdelicQuotientData_QORTX_sameSat_of_not_perp
-- name    : PositivityTheory.AdelicQuotientData.QORTX.sameSat_of_not_perp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:20:22.338289+00:00
-- url     : https://prove2.me/theorems/859b6a69-9093-543f-a250-b655c56fdef3
-- title:
--   QORTX: same Sat of not perp
-- statement:
--   The QORTX construction uses the same Sat of not perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/SameSatakeOfProjection.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/SameSatakeOfProjection.lean#L101-L104

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_27.hex_75.Def_Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_KFiniteCuspForms_CuspSp
import Definitions.hex_fc.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemL2OfBoundedContinuousInvariant
import Definitions.hex_74.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_FiniteGLInvariants_AffineLieInvariants_Imports
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalGLLocalComponentsEventuallySatake
import Definitions.hex_ce.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyMemFixed
import Definitions.hex_3b.hex_08.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_SameSatakeOfProjection
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_LatVecPair_classes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open scoped InnerProductSpace
open PositivityTheory.jumpWindows
open PositivityTheory PositivityTheory.AdelicQuotientData PositivityTheory.AdelicQuotientData.QORTX
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem PositivityTheory.AdelicQuotientData.QORTX.sameSat_of_not_perp {π : CuspSub E a} (hπ : IsNormalised π) {H : Submodule ℂ (L2 (latticeGL E a) μ)}
    (hH : IsSubrep (R (latticeGL E a) μ) H) {π' : CuspSub E a} (h' : IsFinitePartOf μ π' H)
    (hne : ∃ F ∈ classes π.V μ, F ∉ Hᗮ) : SameSat π π' := by sorry
