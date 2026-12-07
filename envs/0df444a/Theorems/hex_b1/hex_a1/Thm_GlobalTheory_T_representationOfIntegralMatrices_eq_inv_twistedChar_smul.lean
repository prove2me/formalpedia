-- Prove2me | Theorems.hex_b1.hex_a1.Thm_GlobalTheory_T_representationOfIntegralMatrices_eq_inv_twistedChar_smul
-- name    : GlobalTheory.T.representationOfIntegralMatrices_eq_inv_twistedChar_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:52:26.242693+00:00
-- url     : https://prove2.me/theorems/b1a1712e-02db-5947-9348-b7168cdfc221
-- title:
--   T: representation Of Integral Matrices eq inv twisted Char smul
-- statement:
--   The T construction uses the representation Of Integral Matrices eq inv twisted Char smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RepresentationOfIntegralMatricesEqInvTwistedCharStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RepresentationOfIntegralMatricesEqInvTwistedCharStatement.lean#L10-L13

import Mathlib
import Definitions.hex_3c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentationOfIntegralMatricesEqInvTwistedChar
import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_18.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOneMem
import Definitions.hex_32.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentationOfIntegralMatricesEqInvTwistedCharStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module TensorProduct GlobalTheory.UseLoc.Cases
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.representationOfIntegralMatrices_eq_inv_twistedChar_smul : ∀ (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) {k : ℕ} (N : Br.G D.nbr i w hw →* Matrix (Fin k) (Fin k) ↥(OL C.LL)) (θ : Br.G D.nbr i w hw →* (↥(OL C.LL))ˣ) (g : Br.G D.nbr i w hw),
    repV C N g = ((tableLineDegreeTwo.charL (LL := ↥C.LL.1) (chiT C θ 1) g)⁻¹ : (↥C.LL.1)ˣ).val • repV C (twistM N θ) g := by sorry
