-- Prove2me | Theorems.hex_d0.hex_cd.Thm_PositivityTheory_SiegelWeilFormula_HeightDict_latM_eq_lat
-- name    : PositivityTheory.SiegelWeilFormula.HeightDict.latM_eq_lat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:43:06.132832+00:00
-- url     : https://prove2.me/theorems/d0cd7926-8c24-5370-832e-36fe3f1231ab
-- title:
--   Height Dict: lat M eq lat
-- statement:
--   The Height Dict construction uses the lat M eq lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HeightLattices/EvLatLatO.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HeightLattices/EvLatLatO.lean#L31-L47

import Definitions.hex_4a.hex_23.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_IsModuleTopologyTens
import Definitions.hex_b1.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_FinAlg
import Definitions.hex_c9.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_EvLatLatO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit PositivityTheory.SiegelWeilFormula.KWhit.Ht
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.HeightDict
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.HeightDict.latM_eq_lat (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (M M' : Matrix (Fin n) (Fin n) (v.adicCompletion F ⊗[F] E))
    (hMM : M * M' = 1) (hM : ∀ i j, M i j ∈ OE E v) (hM' : ∀ i j, M' i j ∈ OE E v) :
    (latM v M : Set (Fin n → v.adicCompletion F ⊗[F] E)) = lat E v n := by sorry
