-- Prove2me | Theorems.hex_92.hex_54.Thm_GlobalTheory_SepPer_Model_exists_pack
-- name    : GlobalTheory.SepPer.Model.exists_pack
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:49:03.564681+00:00
-- url     : https://prove2.me/theorems/9254bc4c-739c-5a05-b915-a32490c33922
-- title:
--   Model: exists pack
-- statement:
--   The Model construction uses the exists pack property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/DecayAtOfPos.lean#L133-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/DecayAtOfPos.lean#L133-L139

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_1e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowBesZeroE
import Definitions.hex_11.hex_90.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DecayAtOfPos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.ChainFr GlobalTheory.SepRows Matrix
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.SepPer GlobalTheory.SepPer.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.SepPer.Model.exists_pack {Y V : HSp D} (d : HermitianOrthogonalExtensionData Y V 1 1) {S : D.what₂.Tau → SPar} {S' : D.what₂.Tau → SPar} (M₀ : DSModel Y S')
    (M : DSModel V S) : ∃ p : Pack M₀ M, Adapted d p.A p.B ∧ p.g₀ ∈ GinfC V ∧
      (∀ τ, p.v₀ τ ∈ GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension.kFin M τ ∧ p.v₀ τ ≠ 0) ∧ ∀ τ, (p.w τ : M₀.H τ) ≠ 0 := by sorry
