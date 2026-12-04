-- Prove2me | Theorems.hex_99.hex_89.Thm_GlobalTheory_AfTensNbhd_zero_mem_intAf
-- name    : GlobalTheory.AfTensNbhd.zero_mem_intAf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:06:31.501271+00:00
-- url     : https://prove2.me/theorems/99895f13-ba73-57a6-a296-490444515823
-- title:
--   Af Tens Nbhd: zero mem int Af
-- statement:
--   The Af Tens Nbhd construction uses the zero mem int Af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsClopenCompactNbhdZero.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsClopenCompactNbhdZero.lean#L30-L31

import Mathlib
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_f7.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitarySchrodinger_b1606ba69d90bc85
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AfTensNbhd
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.AfTensNbhd.zero_mem_intAf : (0 : FiniteAdeleRing (𝓞 F) F) ∈ intAf F := by sorry
