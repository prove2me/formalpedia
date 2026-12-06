-- Prove2me | Theorems.hex_8e.hex_49.Thm_GlobalTheory_FinComm_RhoPure_mulSupport_finite
-- name    : GlobalTheory.FinComm.RhoPure.mulSupport_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:52:26.354972+00:00
-- url     : https://prove2.me/theorems/8e49f9a0-1b67-5ec5-be97-43f1c2746cba
-- title:
--   Rho Pure: mul Support finite
-- statement:
--   The Rho Pure construction uses the mul Support finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepPureTensorLocal.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepPureTensorLocal.lean#L39-L48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_f5.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepPureTensorLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FinComm GlobalTheory.FinComm.RhoPure
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.FinComm.RhoPure.mulSupport_finite {κ : Type} [Finite κ] (φ : ∀ u : Pl F, (κ → Fv F u) → ℂ)
    (hφ : ∀ᶠ u in cofinite, φ u = GlobalTheory.FinComm.indO u) (y : κ → AF F) :
    (Function.mulSupport fun u : Pl F => φ u fun i => evFin F u (y i)).Finite := by sorry
