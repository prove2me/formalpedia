-- Prove2me | Theorems.hex_b5.hex_44.Thm_GlobalTheory_TwV_Xc_SBad_mem_of_mem_divs
-- name    : GlobalTheory.TwV.Xc.SBad.mem_of_mem_divs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:47:03.088068+00:00
-- url     : https://prove2.me/theorems/b5446bde-1635-50e3-9be2-7694f4570519
-- title:
--   SBad: mem of mem divs
-- statement:
--   The SBad construction uses the mem of mem divs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LevelBadPrimesCoprimeResidueChar.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LevelBadPrimesCoprimeResidueChar.lean#L17-L22

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_e7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GidxFacts
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelBadPrimesCoprimeResidueChar
import Theorems.hex_cc.hex_e0.Thm_Formalism_L2_Col_ChainCounts_mem_of_mem_divs
import Theorems.hex_4d.hex_27.Thm_Formalism_L2_Col_mem_of_mem_divs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.SBad

theorem GlobalTheory.TwV.Xc.SBad.mem_of_mem_divs {A : Type} [CommRing A] [IsDedekindDomain A] {a : A} {P : HeightOneSpectrum A}
    (h : P ∈ Formalism.L2.Col.divs a) : a ∈ P.asIdeal := by sorry
