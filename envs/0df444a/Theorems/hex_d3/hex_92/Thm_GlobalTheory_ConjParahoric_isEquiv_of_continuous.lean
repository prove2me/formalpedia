-- Prove2me | Theorems.hex_d3.hex_92.Thm_GlobalTheory_ConjParahoric_isEquiv_of_continuous
-- name    : GlobalTheory.ConjParahoric.isEquiv_of_continuous
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:58:46.995911+00:00
-- url     : https://prove2.me/theorems/d3923a8c-a0fe-5421-b8c0-bf99e2e1b4c3
-- title:
--   Conj Parahoric: is Equiv of continuous
-- statement:
--   The Conj Parahoric construction uses the is Equiv of continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsParahoricTypeVectorAtConjugatePlace.lean#L119-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsParahoricTypeVectorAtConjugatePlace.lean#L119-L132

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_67.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsParahoricTypeVectorAtConjugatePlace
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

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

theorem GlobalTheory.ConjParahoric.isEquiv_of_continuous (c : p.adicCompletion F ≃+* q.adicCompletion E) (hc : Continuous c) :
    ((Valued.v : Valuation (p.adicCompletion F) (WithZero (Multiplicative ℤ))).comap c.symm.toRingHom).IsEquiv
      (ValuativeRel.valuation (q.adicCompletion E)) := by sorry
