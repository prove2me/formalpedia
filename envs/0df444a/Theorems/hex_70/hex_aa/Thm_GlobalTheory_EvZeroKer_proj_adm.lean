-- Prove2me | Theorems.hex_70.hex_aa.Thm_GlobalTheory_EvZeroKer_proj_adm
-- name    : GlobalTheory.EvZeroKer.proj_adm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:23:01.148262+00:00
-- url     : https://prove2.me/theorems/70aaf25a-2260-57a7-b72e-5e34983020db
-- title:
--   Ev Zero Ker: proj adm
-- statement:
--   The Ev Zero Ker construction uses the proj adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneIsPair.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneIsPair.lean#L19-L27

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_2c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFunctionalVanishingStatement
import Definitions.hex_4a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneRestrictionStatement
import Definitions.hex_65.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneIsPair
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.EvZeroKer
open scoped Classical

theorem GlobalTheory.EvZeroKer.proj_adm {F : Type} [Field F] [NumberField F] (κ : Type) [Fintype κ] (y : κ → AF F) :
    (LinearMap.proj (R := ℂ) (φ := fun _ : (κ → AF F) => ℂ) y) ∈ (adeleClass F).adm κ := by sorry
