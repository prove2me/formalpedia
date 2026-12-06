-- Prove2me | Theorems.hex_8f.hex_20.Thm_GlobalTheory_ThK_Dbl_Off_Gen_conj
-- name    : GlobalTheory.ThK.Dbl.Off.Gen.conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:41:09.2698+00:00
-- url     : https://prove2.me/theorems/8f20aaa4-d1d9-5928-8fb1-4cf5ecf5cd04
-- title:
--   Gen: conj
-- statement:
--   The Gen construction uses the conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpen.lean#L115-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpen.lean#L115-L131

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix PositivityTheory.ThKEnd
open GlobalTheory.ThK.Dbl.Off
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
variable {C : Matrix (Fin n) (Fin n) E} {m : UA σ Y.J}

theorem GlobalTheory.ThK.Dbl.Off.Gen.conj (h : Gen C m) {δ : UA σ Y.J} {d d' : Matrix (Fin n) (Fin n) E} (hd : mat δ = incM F d) (hd' : mat δ⁻¹ = incM F d')
    {T T' : Matrix (Fin n) (Fin n) E} (hT : d * C = C * T) (hT' : d' * C = C * T') : Gen C (δ * m * δ⁻¹) := by sorry
