-- Prove2me | Theorems.hex_5a.hex_d2.Thm_P2M_GlobalTheory_TopFrameQ_abelian__of_basis_8ef46589d443
-- name    : P2M_GlobalTheory_TopFrameQ_abelian__of_basis_8ef46589d443
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T05:09:36.222143+00:00
-- url     : https://prove2.me/theorems/5ad28700-1f8c-53ed-b428-3bab7fcc3ff2
-- title:
--   P2 M Global Theory Top Frame Q abelian  of basis 8ef46589d443: P2 M Global Theory Top Frame Q abelian  of basis 8ef46589d443
-- statement:
--   The P2 M Global Theory Top Frame Q abelian  of basis 8ef46589d443 construction uses the P2 M Global Theory Top Frame Q abelian  of basis 8ef46589d443 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepDatumTwistPrimeInvariantCongruentFrames.lean#L65-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepDatumTwistPrimeInvariantCongruentFrames.lean#L65-L72

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtFormOfMemStdAt
import Definitions.hex_a5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumLawK1DepthTwiceM
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumTwistPrimeInvariantCongruentFrames
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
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

theorem P2M_GlobalTheory_TopFrameQ_abelian__of_basis_8ef46589d443 {n n' M : ℕ} (y : HomE E n' n) (hy : ∀ j, abelian₂ P n M (y (Pi.single j 1)))
    {v : Sp E n'} (hv : v ∈ stdAt E n' P) : abelian₂ P n M (y v) := by sorry

alias «GlobalTheory».«TopFrameQ».«abelian₂».«of_basis» := P2M_GlobalTheory_TopFrameQ_abelian__of_basis_8ef46589d443
