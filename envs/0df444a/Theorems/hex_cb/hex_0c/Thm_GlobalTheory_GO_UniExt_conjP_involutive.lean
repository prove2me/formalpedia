-- Prove2me | Theorems.hex_cb.hex_0c.Thm_GlobalTheory_GO_UniExt_conjP_involutive
-- name    : GlobalTheory.GO.UniExt.conjP_involutive
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:55:11.263392+00:00
-- url     : https://prove2.me/theorems/cb0ce3da-7889-5af6-a3ef-436283148eb6
-- title:
--   Uni Ext: conj P involutive
-- statement:
--   The Uni Ext construction uses the conj P involutive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnimodularLatticeLocalConjSymm.lean#L93-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnimodularLatticeLocalConjSymm.lean#L93-L101

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.GO
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.UniExt
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem GlobalTheory.GO.UniExt.conjP_involutive (Q : HeightOneSpectrum (𝓞 E)) : conjPrime₂ (conjPrime₂ Q) = Q := by sorry
