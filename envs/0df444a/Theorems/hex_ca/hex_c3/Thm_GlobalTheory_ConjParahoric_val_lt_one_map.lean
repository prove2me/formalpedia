-- Prove2me | Theorems.hex_ca.hex_c3.Thm_GlobalTheory_ConjParahoric_val_lt_one_map
-- name    : GlobalTheory.ConjParahoric.val_lt_one_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:01:21.111797+00:00
-- url     : https://prove2.me/theorems/cac38326-6dae-55cf-ad4a-c75aea13b960
-- title:
--   Conj Parahoric: val lt one map
-- statement:
--   The Conj Parahoric construction uses the val lt one map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsParahoricTypeVectorAtConjugatePlace.lean#L112-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsParahoricTypeVectorAtConjugatePlace.lean#L112-L117

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_67.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsParahoricTypeVectorAtConjugatePlace
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.ConjParahoric
open Filter Topology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {p : HeightOneSpectrum (𝓞 F)} {q : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.ConjParahoric.val_lt_one_map (f : p.adicCompletion F →+* q.adicCompletion E) (hf : Continuous f) {x : p.adicCompletion F}
    (hx : Valued.v x < 1) : Valued.v (f x) < 1 := by sorry
