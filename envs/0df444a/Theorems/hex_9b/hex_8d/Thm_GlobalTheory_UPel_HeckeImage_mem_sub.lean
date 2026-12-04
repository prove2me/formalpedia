-- Prove2me | Theorems.hex_9b.hex_8d.Thm_GlobalTheory_UPel_HeckeImage_mem_sub
-- name    : GlobalTheory.UPel.HeckeImage.mem_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:18.161638+00:00
-- url     : https://prove2.me/theorems/9b8d3478-14f0-51f9-b4eb-a5b7fc7cb642
-- title:
--   Hecke Image: mem sub
-- statement:
--   The Hecke Image construction uses the mem sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaNsmul.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaNsmul.lean#L41-L42

import Mathlib
import Definitions.hex_ac.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeRel
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_70.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaNsmul
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HeckeImage
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {S : Scheme.{0}}

theorem GlobalTheory.UPel.HeckeImage.mem_sub {D : Datum F} {p N' : ℕ} {s : S ⟶ Sp (D.OEp p)} (o : Obj D p N' s) (g : IntSim D p) (a : D.La) :
    o.eta ((N' / g.k) • g.g N' a) ∈ sub o g := by sorry
