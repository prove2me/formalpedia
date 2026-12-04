-- Prove2me | Theorems.hex_96.hex_5c.Thm_P2M_GlobalTheory_StringDecomp_normV_ne_zero__074c51f4072e
-- name    : P2M_GlobalTheory_StringDecomp_normV_ne_zero__074c51f4072e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:51:23.454835+00:00
-- url     : https://prove2.me/theorems/965c524a-77ce-5b3f-ba9b-8d967715d22a
-- title:
--   P2 M Global Theory String Decomp norm V ne zero  074c51f4072e: P2 M Global Theory String Decomp norm V ne zero  074c51f4072e
-- statement:
--   The P2 M Global Theory String Decomp norm V ne zero  074c51f4072e construction uses the P2 M Global Theory String Decomp norm V ne zero  074c51f4072e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthDecomposition.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthDecomposition.lean#L151-L154

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}

theorem P2M_GlobalTheory_StringDecomp_normV_ne_zero__074c51f4072e {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) : normV w ≠ 0 := by sorry

alias «GlobalTheory».«StringDecomp».«normV_ne_zero'» := P2M_GlobalTheory_StringDecomp_normV_ne_zero__074c51f4072e
