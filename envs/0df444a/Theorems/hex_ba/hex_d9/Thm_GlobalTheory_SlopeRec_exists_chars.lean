-- Prove2me | Theorems.hex_ba.hex_d9.Thm_GlobalTheory_SlopeRec_exists_chars
-- name    : GlobalTheory.SlopeRec.exists_chars
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:39:01.892483+00:00
-- url     : https://prove2.me/theorems/bad9d897-64b6-5708-b5ce-fb3795c111fc
-- title:
--   Slope Rec: exists chars
-- statement:
--   The Slope Rec construction uses the exists chars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsCharsPrime.lean#L116-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsCharsPrime.lean#L116-L126

import Mathlib
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_8e.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HalfLatticeTypes
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffTypeNormsPrincipal
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharsPrime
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
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj hiding kap
open GlobalTheory.LevDesc GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.SlopeRec.exists_chars {K : Type} [Field K] {ζ : K} (h : IsPrimitiveRoot ζ (∏ k, D.host.g k * (D.host.g k - 1))) :
    (∃ ψ : ∀ v : Sq D.host, AddChar (ZMod (D.host.g v.1)) K, IsGenericFamily ψ) ∧
      ∃ om : ∀ k : Fin 2, (ZMod (D.host.g k))ˣ →* Kˣ, IsGeneratorFamily om := by sorry
