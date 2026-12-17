-- Prove2me | Theorems.hex_d9.hex_11.Thm_GlobalTheory_DetOm_div_adl_detOmegaSym
-- name    : GlobalTheory.DetOm.div_adl_detOmegaSym
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:19:37.499538+00:00
-- url     : https://prove2.me/theorems/d9110fb3-ee56-5cf6-ba23-9d403b63beba
-- title:
--   Det Om: div adl det Omega Sym
-- statement:
--   The Det Om construction uses the div adl det Omega Sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorDetOmegaSymSum.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorDetOmegaSymSum.lean#L25-L30

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_21.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorDetOmegaSymSum
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Cartier CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.DetOm

theorem GlobalTheory.DetOm.div_adl_detOmegaSym (D : D7) (O : Setup D) (c : O.s.Comp) : (O.adl0 c (detOmSym D.host.E (D.R.f * O.N))).D = ∑ k : Fin (D.R.f * O.N), (-1 : ℤ) • (O.adl0 c (Finsupp.single (ArIn.ind ∅, none, Sum.inr (k : ℕ)) 1)).D := by sorry
