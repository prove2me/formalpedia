-- Prove2me | Theorems.hex_72.hex_07.Thm_P2M_GlobalTheory_LeviPlaneSection_cA_inclR__eaa8f29c5d21
-- name    : P2M_GlobalTheory_LeviPlaneSection_cA_inclR__eaa8f29c5d21
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T22:34:20.769202+00:00
-- url     : https://prove2.me/theorems/72076437-aeff-5734-aa44-b74a699b1692
-- title:
--   P2 M Global Theory Levi Plane Section c A incl R  eaa8f29c5d21: P2 M Global Theory Levi Plane Section c A incl R  eaa8f29c5d21
-- statement:
--   The P2 M Global Theory Levi Plane Section c A incl R  eaa8f29c5d21 construction uses the P2 M Global Theory Levi Plane Section c A incl R  eaa8f29c5d21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneComplementForm.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneComplementForm.lean#L83-L85

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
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
noncomputable section
open GlobalTheory GlobalTheory.LeviPlaneSection
open Matrix

theorem P2M_GlobalTheory_LeviPlaneSection_cA_inclR__eaa8f29c5d21 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (e : E) : cA σ (inclR (F := F) (AF F) e) = inclR (F := F) (AF F) (σ e) := by sorry

alias «GlobalTheory».«LeviPlaneSection».«cA_inclR'» := P2M_GlobalTheory_LeviPlaneSection_cA_inclR__eaa8f29c5d21
