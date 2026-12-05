-- Prove2me | Theorems.hex_c4.hex_70.Thm_PositivityTheory_KCo_valued_atFin
-- name    : PositivityTheory.KCo.valued_atFin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:11:00.320409+00:00
-- url     : https://prove2.me/theorems/c47029ff-2967-535a-a595-d8c03ddbf82e
-- title:
--   KCo: valued at Fin
-- statement:
--   The KCo construction uses the valued at Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/ContinuousFinId.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/ContinuousFinId.lean#L45-L46

import Definitions.hex_7a.hex_cb.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfFree
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExists
import Definitions.hex_b2.hex_99.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ContinuousFinId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Filter Topology
open Formalism.L2.Host (IsUnitAt atFin)
open Neutral.B1 (Ideles localIdele)
open scoped Pointwise TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.KCo.valued_atFin (w : HeightOneSpectrum (𝓞 E)) (x : Eˣ) :
    Valued.v ((atFin w x : (w.adicCompletion E)ˣ) : w.adicCompletion E) = w.valuation E x := by sorry
