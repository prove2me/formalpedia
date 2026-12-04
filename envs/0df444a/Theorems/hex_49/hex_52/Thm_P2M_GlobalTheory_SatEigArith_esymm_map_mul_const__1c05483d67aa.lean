-- Prove2me | Theorems.hex_49.hex_52.Thm_P2M_GlobalTheory_SatEigArith_esymm_map_mul_const__1c05483d67aa
-- name    : P2M_GlobalTheory_SatEigArith_esymm_map_mul_const__1c05483d67aa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:28:53.965462+00:00
-- url     : https://prove2.me/theorems/49523230-26d2-53c5-a045-0766515d6719
-- title:
--   P2 M Global Theory Sat Eig Arith esymm map mul const  1c05483d67aa: P2 M Global Theory Sat Eig Arith esymm map mul const  1c05483d67aa
-- statement:
--   The P2 M Global Theory Sat Eig Arith esymm map mul const  1c05483d67aa construction uses the P2 M Global Theory Sat Eig Arith esymm map mul const  1c05483d67aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SatakeEigenvalueInvNormalisedEqEsymm.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SatakeEigenvalueInvNormalisedEqEsymm.lean#L8-L14

import Mathlib
import Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDEqSumOfAgree
import Definitions.hex_c2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SatakeEigenvalueInvNormalisedEqEsymm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.SatEigArith

theorem P2M_GlobalTheory_SatEigArith_esymm_map_mul_const__1c05483d67aa (c : ℂ) (s : Multiset ℂ) (k : ℕ) :
    (s.map (· * c)).esymm k = c ^ k * s.esymm k := by sorry

alias «GlobalTheory».«SatEigArith».«esymm_map_mul_const'» := P2M_GlobalTheory_SatEigArith_esymm_map_mul_const__1c05483d67aa
