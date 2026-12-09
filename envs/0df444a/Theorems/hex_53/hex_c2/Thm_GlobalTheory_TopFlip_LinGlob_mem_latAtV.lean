-- Prove2me | Theorems.hex_53.hex_c2.Thm_GlobalTheory_TopFlip_LinGlob_mem_latAtV
-- name    : GlobalTheory.TopFlip.LinGlob.mem_latAtV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T07:18:17.874371+00:00
-- url     : https://prove2.me/theorems/53c225b2-7f76-5e93-9740-6cb536e94520
-- title:
--   Lin Glob: mem lat At V
-- statement:
--   The Lin Glob construction uses the mem lat At V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegWLocalFunctionsThetaPureTensor.lean#L361-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegWLocalFunctionsThetaPureTensor.lean#L361-L383

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_d2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAwayUnitOfPowEqOne
import Definitions.hex_5c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussianDatumFlippedFiniteTensorBigRoute
import Definitions.hex_ea.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerThetaDatumHeisenbergOriented
import Definitions.hex_f2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrthogonalSumSelfDualExists
import Definitions.hex_38.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentBaseFunctionIdentity
import Definitions.hex_be.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAddEquivSymplecticCoordsOrientedModel
import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocPAAAndPrimesNe
import Definitions.hex_79.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegWLocalFunctionsThetaPureTensor
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopFlip
noncomputable section
open GlobalTheory GlobalTheory.TopFlip GlobalTheory.TopFlip.LinGlob
open GlobalTheory.BigDat GlobalTheory.WeilM GlobalTheory.BigDat.GraphHeis
variable {D : D7} {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GridData L sc}

theorem GlobalTheory.TopFlip.LinGlob.mem_latAtV {t : T} {i j : ℕ} {e : Num G i j} {Bs : Base D.host.F D.host.E} {Γ : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.Geo G i j}
    {X : Chars D.host.F D.host.E} (h : IsTied t i j e Bs Γ X) (w : Pl D.host.E)
    (hw : ((D.host.QS * D.host.q * D.host.d * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ w.asIdeal) (u : Pt G i j)
    (hat : At (evFin D.host.F (w.under (𝓞 D.host.F))) u) (hu : ptEquiv e u ∈ homLatA G i j) :
    u ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.latAtV Γ.V Γ.W (w.under (𝓞 D.host.F)) := by sorry
