-- Prove2me | Theorems.hex_97.hex_0c.Thm_QEC_Coding_CSSGibbs_jointProbability_nonneg
-- name    : QEC.Coding.CSSGibbs.jointProbability_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:41:16.951867+00:00
-- url     : https://prove2.me/theorems/970cf5b9-df77-4173-8fbd-99a91d75ff5e
-- title:
--   CSSGibbs: joint Probability nonneg
-- statement:
--   The CSSGibbs construction uses the joint Probability nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Gibbs.lean#L155-L160
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Gibbs.lean#L155-L160

import Definitions.hex_c7.hex_b3.Def_QEC_Coding_CSS_GibbsSyndrome_Spectrum
import Definitions.hex_e3.hex_d2.Def_QEC_Semantics_Dynamics_Davies_Hamiltonian
import Definitions.hex_d0.hex_06.Def_QEC_Coding_CSS_GibbsSyndrome_Gibbs
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.CSSGibbs
open Classical PauliSymplectic StabilizerCode Semantics Semantics.Davies Semantics.ThermalEncoding
open scoped BigOperators
variable {ι κP κQ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κP] [Fintype κQ] [DecidableEq κP] [DecidableEq κQ]
variable (P : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κP)
  (Q : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κQ)
  (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
attribute [local instance] QEC.Coding.CSSGibbs._p2m_local_instance_28fb820634_14
attribute [local instance] QEC.Coding.CSSGibbs._p2m_local_instance_28fb820634_15

theorem QEC.Coding.CSSGibbs.jointProbability_nonneg (β : ℝ) (s : Word (ZMod 2) (Sum κP κQ)) :
    0 ≤ jointProbability P Q β s := by sorry
