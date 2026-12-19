-- Prove2me | Theorems.hex_d0.hex_e6.Thm_UpperTheory_V_Sd_Wc_LDat_Cmp_toInf
-- name    : UpperTheory.V.Sd.Wc.LDat.Cmp.toInf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:19:26.739089+00:00
-- url     : https://prove2.me/theorems/d0e6f65d-a2d3-5238-99fc-b06bd9595baf
-- title:
--   Cmp: to Inf
-- statement:
--   The Cmp construction uses the to Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ShortLatticeUnitarize/CmpResplit.lean#L203-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ShortLatticeUnitarize/CmpResplit.lean#L203-L204

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Definitions.hex_7c.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CmpResplit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep UpperTheory.V.Af
open scoped Matrix NNReal
open UpperTheory UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.Wc
variable (F : Type) [Field F] [NumberField F]
variable {F}
open UpperTheory.V.Sd.Wc.LDat
variable {l : ℕ} [Fact l.Prime] {ι : Qbar l ≃+* ℂ} (D : LDat F ι)

theorem UpperTheory.V.Sd.Wc.LDat.Cmp.toInf {D : LDat F ι} {Q : DefQuat F} (h : D.Cmp Q) (γ : Q.Dˣ) : Q.toInf γ = D.gl (Q.toFin γ) := by sorry
