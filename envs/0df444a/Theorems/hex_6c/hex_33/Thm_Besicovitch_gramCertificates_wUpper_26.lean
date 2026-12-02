-- Prove2me | Theorems.hex_6c.hex_33.Thm_Besicovitch_gramCertificates_wUpper_26
-- name    : Besicovitch.gramCertificates_wUpper_26
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:49.821532+00:00
-- url     : https://prove2.me/theorems/6c33b602-8685-577d-8b59-f98d23609f63
-- title:
--   Besicovitch: gram Certificates w Upper 26
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L625-L626
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L625-L626

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_26 :
    (gramCertificates 26).wUpper = 1 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_26
