-- Prove2me | Theorems.hex_a0.hex_d9.Thm_GlobalTheory_UnitaryBC_NonSplit_cT_locGL_mul
-- name    : GlobalTheory.UnitaryBC.NonSplit.cT_locGL_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:23:01.714005+00:00
-- url     : https://prove2.me/theorems/a0d939f0-9d9a-53df-866f-fa34102c9d28
-- title:
--   Non Split: c T loc GL mul
-- statement:
--   The Non Split construction uses the c T loc GL mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLocalUnitaryEmbeddingDefiniteUnitaryNonspl.lean#L35-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLocalUnitaryEmbeddingDefiniteUnitaryNonspl.lean#L35-L61

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_fe.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalUnitaryEmbeddingDefiniteUnitaryNonspl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.UG
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.NonSplit
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.UnitaryBC.NonSplit.cT_locGL_mul (c : E ≃+* E) {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (s : w.adicCompletion E →+* w.adicCompletion E) (hs : ∀ x : E, s (algebraMap E _ x) = algebraMap E _ (c x))
    (hv : ∀ x, Valued.v (s x) = Valued.v x) (g : GL (Fin n) (w.adicCompletion E)) (hg : cT s g.val * g.val = 1) :
    cT (conjFin c) (locGL E n w g).val * (locGL E n w g).val = 1 := by sorry
