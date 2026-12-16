-- Prove2me | Theorems.hex_65.hex_f8.Thm_GlobalTheory_KeyValZero_val_inv_root
-- name    : GlobalTheory.KeyValZero.val_inv_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:48:18.360484+00:00
-- url     : https://prove2.me/theorems/65f84f60-e3d0-5a8a-badf-5bf3ff617dd9
-- title:
--   Key Val Zero: val inv root
-- statement:
--   The Key Val Zero construction uses the val inv root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralFramePointStalk.lean#L157-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralFramePointStalk.lean#L157-L183

import Mathlib
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiAt
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PolyBetween
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaExponentsDominantLastEntryOneDegree
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferent
import Definitions.hex_f3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyTwistedSectionComponent
import Definitions.hex_eb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFramePointStalk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyValZero
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LamT GlobalTheory.KeyFourth GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
open GlobalTheory.KeyIntegralVal GlobalTheory.ShFam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.KeyValZero.val_inv_root {T : CDVR} {io : c.F →+* T.Fr} (y : IntFr Xo c T io)
    (ho : ∀ a, io a ∈ (algebraMap T.V T.Fr).range) {ε : Rul Xo c} (hε : ε * ε = ε) (hZ : evI y ε ≠ 0)
    (ρ K : (Rul Xo c)ˣ) {a : c.F} (ha : a ≠ 0) (haK : ε * (ρ : Rul Xo c) ^ 4 = a • (ε * (K : Rul Xo c)))
    (hK : vV T.V (evI y (K : Rul Xo c)) = 0) : vV T.V (evI y (ε * ((ρ⁻¹ : (Rul Xo c)ˣ) : Rul Xo c))) = 0 := by sorry
