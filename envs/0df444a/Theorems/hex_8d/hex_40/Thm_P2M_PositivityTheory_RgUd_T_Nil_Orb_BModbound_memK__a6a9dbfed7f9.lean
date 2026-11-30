-- Prove2me | Theorems.hex_8d.hex_40.Thm_P2M_PositivityTheory_RgUd_T_Nil_Orb_BModbound_memK__a6a9dbfed7f9
-- name    : P2M_PositivityTheory_RgUd_T_Nil_Orb_BModbound_memK__a6a9dbfed7f9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:21:16.149068+00:00
-- url     : https://prove2.me/theorems/8d4014f0-2eb5-5138-97b1-65ec827e19df
-- title:
--   P2 M Positivity Theory Rg Ud T Nil Orb BModbound mem K  a6a9dbfed7f9: P2 M Positivity Theory Rg Ud T Nil Orb BModbound mem K  a6a9dbfed7f9
-- statement:
--   The P2 M Positivity Theory Rg Ud T Nil Orb BModbound mem K  a6a9dbfed7f9 construction uses the P2 M Positivity Theory Rg Ud T Nil Orb BModbound mem K  a6a9dbfed7f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/ModulusBounds/MemK.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/ModulusBounds/MemK.lean#L30-L32

import Definitions.hex_fd.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_MemStabIff
import Definitions.hex_5e.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_MemK
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix Module ValuativeRel MeasureTheory GroundTheory.Automorphic.GLnLocal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BModbound
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem P2M_PositivityTheory_RgUd_T_Nil_Orb_BModbound_memK__a6a9dbfed7f9 (K : Subgroup (GL (Fin n) k)) (g u : GL (Fin n) k) :
    u ∈ K.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * u * g ∈ K := by sorry

alias «PositivityTheory».«RgUd».«T».«Nil».«Orb».«BModbound».«memK'» := P2M_PositivityTheory_RgUd_T_Nil_Orb_BModbound_memK__a6a9dbfed7f9
