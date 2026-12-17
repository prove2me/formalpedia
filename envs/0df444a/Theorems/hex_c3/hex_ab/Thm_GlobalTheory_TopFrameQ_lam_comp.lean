-- Prove2me | Theorems.hex_c3.hex_ab.Thm_GlobalTheory_TopFrameQ_lam_comp
-- name    : GlobalTheory.TopFrameQ.lam_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T05:45:34.819326+00:00
-- url     : https://prove2.me/theorems/c3abee76-c5ce-5a1c-9dda-aace7523b1f1
-- title:
--   Top Frame Q: lam comp
-- statement:
--   The Top Frame Q construction uses the lam comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepDatumTwistPrimeInvariantCongruentFrames.lean#L141-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepDatumTwistPrimeInvariantCongruentFrames.lean#L141-L146

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtFormOfMemStdAt
import Definitions.hex_a5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumLawK1DepthTwiceM
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumTwistPrimeInvariantCongruentFrames
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.TopStep GlobalTheory.TopLaw
open GlobalTheory GlobalTheory.TopFrameQ
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.TopFrameQ.lam_comp {n' n M D : ℕ} {a : Sp E n' ≃ₗ[E] Sp E n'} {b : Sp E n ≃ₗ[E] Sp E n}
    (ha : a ∈ GLint E n' P) (hb : b ∈ GLint E n P)
    (hbc : ∀ w ∈ stdAt E n P, ((qOf P : E) ^ D)⁻¹ • (b w - w) ∈ stdAt E n P)
    (hMD : M + 1 ≤ D) (y : HomE E n' n) (hy : ∀ j, abelian₂ P n M (y (Pi.single j 1))) :
    ∀ j, abelian₂ P n M ((b.toLinearMap ∘ₗ y ∘ₗ a.toLinearMap) (Pi.single j 1)) := by sorry
