-- Prove2me | Theorems.hex_a7.hex_e3.Thm_GlobalTheory_EtaTildeOddParity_isEtaTilde_of_odd
-- name    : GlobalTheory.EtaTildeOddParity.isEtaTilde_of_odd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:46:27.813524+00:00
-- url     : https://prove2.me/theorems/a7e37bd5-12fc-5492-94d3-a62cc26a5416
-- title:
--   Eta Tilde Odd Parity: is Eta Tilde of odd
-- statement:
--   The Eta Tilde Odd Parity construction uses the is Eta Tilde of odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsUnramifiedEtaTildeOfOddExponentSum.lean#L39-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsUnramifiedEtaTildeOfOddExponentSum.lean#L39-L63

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoInfMulProd
import Definitions.hex_99.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameHeckeCharTrivialOnFiniteUnitsCongOne
import Definitions.hex_30.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedEtaTildeOfOddExponentSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.EtaTildeOddParity

theorem GlobalTheory.EtaTildeOddParity.isEtaTilde_of_odd : ∀ (D : D7) (c : (AE D)ˣ →* Circle) (χ : Formalism.L2.Host.HChar D.host.E), ChrEq c χ → Formalism.L2.Host.IsEtaT D.host χ → ∀ (μ : (AE D)ˣ →* Circle) (n m : ℕ), ResEta D μ n → ResEta D (μ * c⁻¹) m → Odd (n + m) → IsEtaTilde D c := by sorry
