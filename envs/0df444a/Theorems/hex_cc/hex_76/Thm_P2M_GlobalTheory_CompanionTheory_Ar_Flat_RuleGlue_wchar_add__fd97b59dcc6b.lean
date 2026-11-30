-- Prove2me | Theorems.hex_cc.hex_76.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_wchar_add__fd97b59dcc6b
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_wchar_add__fd97b59dcc6b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:26:22.012158+00:00
-- url     : https://prove2.me/theorems/cc7677bf-2108-582b-acdb-cbf4dbe273c9
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Rule Glue wchar add  fd97b59dcc6b: P2 M Global Theory Companion Theory Ar Flat Rule Glue wchar add  fd97b59dcc6b
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Rule Glue wchar add  fd97b59dcc6b construction uses the P2 M Global Theory Companion Theory Ar Flat Rule Glue wchar add  fd97b59dcc6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatLineIdempotentSections.lean#L253-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatLineIdempotentSections.lean#L253-L255

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_6d.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointVectorsStatement
import Definitions.hex_82.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameBorelChangeVectorsStatement
import Definitions.hex_3f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatModelTorusRingStatement
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatLineIdempotentSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_wchar_add__fd97b59dcc6b {S : Type} [CommRing S] (e e' : Formalism.L2.Pj.Ix D → ℕ) (t : Formalism.L2.Pj.Ix D → Sˣ) :
    Formalism.L2.Pj.wchar (e + e') t = Formalism.L2.Pj.wchar e t * Formalism.L2.Pj.wchar e' t := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«RuleGlue».«wchar_add'» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_wchar_add__fd97b59dcc6b
