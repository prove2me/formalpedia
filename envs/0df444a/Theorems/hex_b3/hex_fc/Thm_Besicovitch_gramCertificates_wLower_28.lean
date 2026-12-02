-- Prove2me | Theorems.hex_b3.hex_fc.Thm_Besicovitch_gramCertificates_wLower_28
-- name    : Besicovitch.gramCertificates_wLower_28
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:09:04.071159+00:00
-- url     : https://prove2.me/theorems/b3fc68e7-8c7e-5594-98f6-3abb498514fe
-- title:
--   Besicovitch: gram Certificates w Lower 28
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L646-L647
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L646-L647

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_28 :
    (gramCertificates 28).wLower = 13 / 20 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_28
